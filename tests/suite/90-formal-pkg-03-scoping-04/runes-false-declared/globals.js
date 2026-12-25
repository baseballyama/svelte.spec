import { call, text } from './stores.js';

Object.assign(globalThis, {
	state: call('global state'),
	derived: call('global derived'),
	effect: call('global effect')
});
