import { call, text } from './stores.js';

Object.assign(globalThis, {
	ScopingFoo: text('global ScopingFoo'),
	_scoping: text('global _scoping'),
	éscoping: text('global éscoping'),
	ZScoping: text('global ZScoping')
});
