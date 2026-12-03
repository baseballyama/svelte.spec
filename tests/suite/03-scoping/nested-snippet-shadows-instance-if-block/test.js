import { defineTest } from '#harness';

export default defineTest({
	spec: ['scope.shadowing', 'scope.fragment'],
	description: 'A snippet declared in an if branch shadows an instance binding of the same name inside that branch; outside the branch the name denotes the instance binding, initially, after it changes, and after the branch is removed and re-inserted',
	kind: 'runtime',
	html: '<button>inc</button><button>toggle</button><span>a function</span><p>1</p>',

	test({ target, assert, flushSync }) {
		const [inc, toggle] = target.querySelectorAll('button');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><span>a function</span><p>2</p>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><p>2</p>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><span>a function</span><p>2</p>');
	}
});
