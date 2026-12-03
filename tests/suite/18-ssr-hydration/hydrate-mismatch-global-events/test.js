import { defineTest } from '#harness';

export default defineTest({
	spec: ['api.hydrate.mismatch-recover', 'api.hydrate.recover-cleanup', 'hydrate.mismatch.trailing', 'hydrate.mismatch.warning'],
	description: 'When hydration fails because a node follows the content of the root instance and hydrate recovers by mounting, the listeners of svelte:window, svelte:document and svelte:body added by the failed attempt are removed: one click runs each handler of the mounted instance once (adapted port of runtime-runes/event-global-hydration-error-cleanup, whose mismatch comes from invalid HTML that the parser repairs, which is implementation-defined; hydrate only: tests a crafted target)',
	kind: 'runtime',
	modes: ['hydrate'],
	runtimeWarnings: ['hydration_mismatch'],
	async test({ target, instance, assert, document, logs, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const html = target.innerHTML;
		const i = html.lastIndexOf('</p>') + '</p>'.length;
		const d = document.createElement('div');
		d.innerHTML = html.slice(0, i) + '<i>x</i>' + html.slice(i);
		document.body.appendChild(d);
		// only the instances created with listen: true log; the instance hydrated by the harness does not
		const exports = hydrate(Self, { target: d, props: { listen: true } });
		flushSync();
		assert.htmlEqual(d.innerHTML, '<p>content</p>');
		logs.length = 0;
		d.click();
		flushSync();
		assert.deepEqual(logs, ['body', 'document', 'window']);
		await unmount(exports);
		logs.length = 0;
		d.click();
		flushSync();
		assert.deepEqual(logs, []);
		d.remove();
	}
});
