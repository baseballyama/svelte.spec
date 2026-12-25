import { call, text } from './stores.js';

Object.assign(globalThis, {
	state: call('global state'),
	derived: call('global derived'),
	effect: call('global effect'),
	props: call('global props'),
	bindable: call('global bindable'),
	inspect: call('global inspect'),
	host: call('global host'),
	scopingLower: text('global scopingLower'),
	ScopingUpper: text('global ScopingUpper')
});
