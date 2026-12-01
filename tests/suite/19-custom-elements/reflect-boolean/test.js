import { defineTest } from '#harness';

export default defineTest({
	spec: ["ce.reflect.boolean"],
	description: "A reflected Boolean prop is written as an empty attribute when truthy and removed otherwise (client only: custom element classes exist only on the client)",
	kind: 'runtime',
	modes: ['client'],
	compileOptions: { customElement: true },

	async test({ assert, flushSync, logs, target }) {
		const el = document.createElement('ce-t-reflect-boolean');
		document.body.append(el);
		await Promise.resolve();
		assert.equal(el.getAttribute('on'), '');
		el.on = false;
		flushSync();
		assert.equal(el.hasAttribute('on'), false);
		el.on = 'yes';
		flushSync();
		assert.equal(el.getAttribute('on'), '');
		assert.equal(el.on, true);
		el.remove();
	}
});
