import { defineTest } from '#harness';

export default defineTest({
	spec: ['html-tag.hydrate.warning'],
	description: 'A svelte-ignore hydration_html_changed comment suppresses the warning for a differing {@html} value (hydrate only: hydrates with props that differ from the server render)',
	kind: 'runtime',
	modes: ['hydrate'],
	compileOptions: { dev: true },
	async test({ target, instance, assert, document, warnings, flushSync }) {
		const { hydrate, unmount, Self } = instance.api;
		const d = document.createElement('div');
		d.innerHTML = target.innerHTML;
		document.body.appendChild(d);
		const exports = hydrate(Self, { target: d, props: { value: '<i>b</i>' } });
		flushSync();
		assert.htmlEqual(d.querySelector('div').innerHTML, '<b>a</b>');
		assert.deepEqual(warnings, []);
		await unmount(exports);
		d.remove();
	}
});
