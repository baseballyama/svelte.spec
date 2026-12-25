let a = $state(0);
let b = $state(0);

export const setA = (v) => (a = v);
export const getB = () => b;

export const start = () =>
	$effect.root(() => {
		const inner = $derived.by(() => {
			$effect(() => () => {
				b = 1;
			});
			return 0;
		});

		const outer = $derived.by(() => {
			if (a < 1) inner;
			return a;
		});

		$effect(() => {
			console.log('outer ' + outer);
		});
	});
