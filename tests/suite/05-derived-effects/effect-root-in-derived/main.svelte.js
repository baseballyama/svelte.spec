export function run(flushSync) {
	const box = $state({ v: 0 });
	const d = $derived.by(() => {
		const v = box.v;
		$effect.root(() => {
			$effect(() => {
				console.log('root effect ' + v);
				return () => console.log('root teardown ' + v);
			});
		});
		return v;
	});
	console.log('read ' + d);
	flushSync();
	box.v = 1;
	console.log('read ' + d);
	flushSync();
}
