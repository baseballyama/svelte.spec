import { defineTest } from '#harness';

export default defineTest({
	spec: ["snippet.params.defaults-reactive", "snippet.params.defaults"],
	description: "While the argument is undefined, a parameter with a default value follows the signals read by the default value, updating the body in place; when the argument is defined the default value is not used",
	kind: "runtime",
	html: "<button>inc</button><button>toggle</button><p>0</p>",

	test({ target, assert, flushSync }) {
		const [inc, toggle] = target.querySelectorAll('button');
		const p = target.querySelector('p');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><p>1</p>');
		assert.equal(target.querySelector('p'), p);
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><p>x</p>');
		inc.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><p>x</p>');
		toggle.click();
		flushSync();
		assert.htmlEqual(target.innerHTML, '<button>inc</button><button>toggle</button><p>2</p>');
		assert.equal(target.querySelector('p'), p);
	}
});
