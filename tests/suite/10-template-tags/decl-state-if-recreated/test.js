import { defineTest } from '#harness';

export default defineTest({
	spec: ['decl.state', 'decl.derived', 'decl.evaluate-once'],
	description: 'State declared by a declaration tag in an if branch is initialized each time the branch is created, from the current value of its initializer; while the branch exists, a change of that value does not reset it (ported from runtime-runes/declaration-tags)',
	kind: 'runtime',
	html: '<button>toggle</button><button>initial</button><button>2</button><p>4 total</p>',

	test({ target, assert, flushSync }) {
		const [toggle, initial] = target.querySelectorAll('button');
		target.querySelectorAll('button')[2].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>initial</button><button>3</button><p>6 total</p>');
		initial.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>initial</button><button>3</button><p>6 total</p>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>initial</button>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>initial</button><button>3</button><p>6 total</p>');
		target.querySelectorAll('button')[2].click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>toggle</button><button>initial</button><button>4</button><p>8 total</p>');
	}
});
