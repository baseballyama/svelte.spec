import { defineTest } from '#harness';

export default defineTest({
	spec: ["state.proxy.delete", "state.proxy.ownkeys", "state.proxy.ownkeys-order", "state.equality.strict"],
	description: "Setting an equal value changes nothing; deleting a key updates Object.keys and JSON.stringify; re-adding it gives it back its position among the target's keys, because the target still has b and its source is no longer ~missing~ (a,b,c, unlike an ordinary object, where it would come last: a,c,b) (StateProxyOwnKeys step 3; port of runtime-runes/state-delete-property)",
	kind: 'runtime',
	html: '<button>set</button><button>delete</button><button>re-add</button><p>a,b,c</p><p>{"a":1,"b":2,"c":3}</p>',

	test({ target, assert, flushSync }) {
		const [set, del, readd] = target.querySelectorAll('button');
		const buttons = '<button>set</button><button>delete</button><button>re-add</button>';
		set.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, buttons + '<p>a,b,c</p><p>{"a":1,"b":2,"c":3}</p>');
		del.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, buttons + '<p>a,c</p><p>{"a":1,"c":3}</p>');
		readd.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, buttons + '<p>a,b,c</p><p>{"a":1,"b":4,"c":3}</p>');
	}
});
