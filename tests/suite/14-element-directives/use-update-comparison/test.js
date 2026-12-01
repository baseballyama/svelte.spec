import { defineTest } from '#harness';

export default defineTest({
	spec: ["use.update.comparison"],
	description: "update is called on the first re-evaluation even when the value equals the initial one, then only when the value differs (SafeEquals) from the last update value; objects always update",
	kind: 'runtime',
	html: '<button>swap</button><button>same sum</button><button>new sum</button><button>same object</button><button>new object</button><div></div><p></p>',
	test({ target, assert, logs, flushSync }) {
		const [swap, same, next, sameObject, newObject] = target.querySelectorAll('button');
		logs.length = 0;
		swap.click();
		flushSync();
		assert.deepEqual(logs, [['update', 3]], 'first re-evaluation updates although the sum is still 3');
		same.click();
		flushSync();
		assert.deepEqual(logs, [['update', 3]], 'same value as last update: no update');
		next.click();
		flushSync();
		assert.deepEqual(logs, [['update', 3], ['update', 4]]);
		sameObject.click();
		flushSync();
		assert.equal(logs.length, 2, 'writing the same object is not a change');
		newObject.click();
		flushSync();
		assert.deepEqual(logs.slice(2).map((l) => l[0]), ['update']);
	}
});
