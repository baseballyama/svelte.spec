const counter = $state({ n: 0 });

export const stop = $effect.root(() => {
	console.log('root');
	$effect(() => {
		console.log('effect ' + counter.n);
		return () => console.log('teardown ' + counter.n);
	});
});

export function inc() {
	counter.n++;
}
