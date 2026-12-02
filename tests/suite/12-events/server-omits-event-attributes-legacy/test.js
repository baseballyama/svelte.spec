import { defineTest } from '#harness';

export default defineTest({
	spec: ['event.server.omitted', 'event.custom-element'],
	description: 'Legacy mode: server rendering neither serializes event attributes (including quoted ones and those of custom elements) nor evaluates their handler expressions',
	kind: 'ssr',
	compileOptions: { runes: false },
	html: '<button>x</button><custom-el></custom-el>',
	testServer({ assert, logs }) {
		assert.deepEqual(logs, []);
	}
});
