export function run(flushSync) {
	const stop = $effect.root(() => {
		$effect(5);
		console.log('after $effect(5)');
	});
	try {
		flushSync();
		console.log('no error');
	} catch (e) {
		console.log(e instanceof TypeError);
	}
	stop();
}
