import { fork, hydratable } from 'svelte';

try {
	fork(() => {
		console.log('in fork plain');
	});
	console.log('fork: ok');
} catch (e) {
	console.log('fork', e);
}
try {
	const v = hydratable('plain', () => {
		console.log('in plain');
		return 1;
	});
	console.log(`plain: ${v}`);
} catch (e) {
	console.log('plain', e);
}
