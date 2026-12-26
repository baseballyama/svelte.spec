// Runs in a new process. A plain module: the compiler does not see it.
import { fork, hydratable } from 'svelte';

try {
	fork(() => {
		console.log('in fork before');
	});
	console.log('fork: ok');
} catch (e) {
	console.log('fork', e);
}
try {
	const v = hydratable('before', () => {
		console.log('in before');
		return 1;
	});
	console.log(`before: ${v}`);
} catch (e) {
	console.log('before', e);
}
await import('./plain.js');
try {
	fork(() => {
		console.log('in fork between');
	});
	console.log('fork: ok');
} catch (e) {
	console.log('fork', e);
}
try {
	const v = hydratable('between', () => {
		console.log('in between');
		return 1;
	});
	console.log(`between: ${v}`);
} catch (e) {
	console.log('between', e);
}
await import('./Async.svelte');
try {
	fork(() => {
		console.log('in fork after');
	});
	console.log('fork: ok');
} catch (e) {
	console.log('fork', e);
}
try {
	const v = hydratable('after', () => {
		console.log('in after');
		return 1;
	});
	console.log(`after: ${v}`);
} catch (e) {
	console.log('after', e);
}
