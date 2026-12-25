<script>
	let n = $state(0);
	let w = $state('0px');
	let c = $state('red');
	let d = $state(null);
	const steps = [
		() => {},
		() => { n = 1; w = '2px'; },
		() => { n = null; c = ''; d = 'none'; },
		() => { w = undefined; c = 'blue'; },
		() => { n = 0; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:opacity={n} style:z-index={n} style:width={w} style:color={c} style:display={d}></p>
