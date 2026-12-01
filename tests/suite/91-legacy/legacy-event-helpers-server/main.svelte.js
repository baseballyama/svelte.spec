import {
	handlers,
	createBubbler,
	once,
	preventDefault,
	self,
	stopImmediatePropagation,
	stopPropagation,
	trusted,
	passive,
	nonpassive
} from 'svelte/legacy';

export function call_all() {
	const fn = () => {
		throw new Error('called');
	};
	return [
		handlers(fn, fn),
		createBubbler(),
		once(fn),
		preventDefault(fn),
		self(fn),
		stopImmediatePropagation(fn),
		stopPropagation(fn),
		trusted(fn),
		passive({}, ['click', () => fn]),
		nonpassive({}, ['click', () => fn])
	];
}
