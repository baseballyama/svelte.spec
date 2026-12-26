import { flushSync, fork, hydratable } from 'svelte';
import './Async.svelte';

let s0 = $state.raw(0);

export function run() {
	s0 = 1;
	try {
		fork(() => {
			console.log('in fork');
			s0 = 2;
			try {
				fork(() => {
					console.log('in inner fork');
				});
				console.log('fork: ok');
			} catch (e) {
				console.log('fork', e);
			}
			try {
				const v = hydratable('a', () => {
					console.log('in a');
					return 1;
				});
				console.log(`a: ${v}`);
			} catch (e) {
				console.log('a', e);
			}
		});
		console.log('fork: ok');
	} catch (e) {
		console.log('fork', e);
	}
	console.log(`s0=${s0}`);
	try {
		const v = hydratable('b', () => {
			console.log('in b');
			try {
				fork(() => {
					console.log('in fork in b');
				});
				console.log('fork: ok');
			} catch (e) {
				console.log('fork', e);
			}
			try {
				const v = hydratable('c', () => {
					console.log('in c');
					return 3;
				});
				console.log(`c: ${v}`);
			} catch (e) {
				console.log('c', e);
			}
			return 2;
		});
		console.log(`b: ${v}`);
	} catch (e) {
		console.log('b', e);
	}
	try {
		const v = hydratable('d', () => {
			console.log('in d');
			throw 4;
		});
		console.log(`d: ${v}`);
	} catch (e) {
		console.log('d', e);
	}
	try {
		fork(() => {
			console.log('in failing fork');
			s0 = 5;
			throw 6;
		});
		console.log('fork: ok');
	} catch (e) {
		console.log('fork', e);
	}
	console.log(`s0=${s0}`);
	flushSync();
	try {
		fork(() => {
			console.log('in fork after flush');
		});
		console.log('fork: ok');
	} catch (e) {
		console.log('fork', e);
	}
	const stop = $effect.root(() => {
		$effect(() => {
			console.log('effect');
			try {
				fork(() => {
					console.log('in fork in effect');
				});
				console.log('fork: ok');
			} catch (e) {
				console.log('fork', e);
			}
			try {
				const v = hydratable('e', () => {
					console.log('in e');
					return 7;
				});
				console.log(`e: ${v}`);
			} catch (e) {
				console.log('e', e);
			}
		});
	});
	flushSync();
	stop();
}
