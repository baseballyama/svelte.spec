import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.field.private-receiver", "state.field.forms"],
	description: "A public state field count and a private state field #count of the same class are independent",
	kind: 'runtime',
	html: '<button>public</button><button>private</button><p>0 10</p>',

	test({ target, assert, flushSync }) {
		const [pub, priv] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		pub.click();
		flushSync();
		assert.equal(p.textContent, '1 10');
		priv.click();
		flushSync();
		assert.equal(p.textContent, '1 11');
	}
});
