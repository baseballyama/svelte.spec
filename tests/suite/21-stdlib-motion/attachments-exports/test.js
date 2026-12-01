import { defineTest } from '#harness';

export default defineTest({
	spec: ["lib.attachments.exports","lib.attachments.key.symbol"],
	description: "svelte/attachments exports createAttachmentKey and fromAction; createAttachmentKey returns a new Symbol at each call",
	modes: ["client","server"],
	kind: "runtime",
	test({ module, assert }) {
		assert.equal(typeof module.createAttachmentKey, 'function');
		assert.equal(typeof module.fromAction, 'function');
		const a = module.createAttachmentKey();
		const b = module.createAttachmentKey();
		assert.equal(typeof a, 'symbol');
		assert.equal(typeof b, 'symbol');
		assert.notEqual(a, b);
	},
	testServer({ module, assert }) {
		assert.equal(typeof module.createAttachmentKey, 'function');
		assert.equal(typeof module.fromAction, 'function');
		assert.equal(typeof module.createAttachmentKey(), 'symbol');
	},
});
