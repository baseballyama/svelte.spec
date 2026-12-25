<script>
	let x = $state('red');
	let y = $state(null);
	const steps = [
		() => {},
		() => { y = '5px'; },
		() => { x = null; },
		() => { x = 'green'; y = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style="color: blue; top: 1px; left: 2px" style:color={x} style:top={y}></p>
<p style:color={x} style="color: blue !important; top: 1px; left: 2px" style:top={y}></p>
<p style:top={y} style:color={x} style={'top: 1px !important; color: blue; left: 2px !important'}></p>
<p style:color={x} {...{ style: 'color: blue !important; left: 2px' }} style:top={y}></p>
<svelte:element this={'p'} style:color={x} style="left: 2px; color: blue; top: 1px" style:top={y}></svelte:element>
