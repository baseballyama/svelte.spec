let a = $state(0);
let b = $state(0);

export const setA = (v) => (a = v);
export const setB = (v) => (b = v);

export const start = () =>
	$effect.root(() => {
		const inner = $derived.by(() => {
			$effect(() => () => console.log('teardown ' + b));
			return 0;
		});

		const outer = $derived.by(() => {
			console.log('evaluate');
			if (a < 1) inner;
		});

		$effect(() => {
			outer;
		});
	});
