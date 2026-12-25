let a = $state(0);

export const set = (v) => (a = v);

export const start = () =>
	$effect.root(() => {
		const value = $derived.by(() => {
			$effect(() => () => console.log('suspended ' + a));
			return 0;
		});

		const stop = $effect.root(() => {
			$effect(() => {
				value;
			});
		});

		$effect(() => {
			a;
			return () => {
				stop();
				console.log('teardown ' + a);
			};
		});
	});
