<script>
	let x = 0;
	switch (1) {
		case 1:
			$: x = 1;
	}
	try {
		$: x = 2;
	} catch {
		$: x = 3;
	} finally {
		$: x = 4;
	}
	class A {
		static {
			$: x = 5;
		}
		f = () => {
			$: x = 6;
		};
	}
	function d(a = () => {
		$: x = 7;
	}) {
		return a;
	}
</script>

{#snippet s(a = (() => {
	$: return 1;
})())}{a}{/snippet}
{@render s((() => {
	$: return 2;
})())}
{#key (() => {
	$: return x;
})()}b{/key}
