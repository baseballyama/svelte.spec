<script>
	let v = $state([]);
	let w = $state('');
	const steps = [
		() => {},
		() => { w = 'r'; },
		() => { v = ['q', 1]; },
		() => { v = ''; w = null; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:--x={v} style:--y={w}></p>
<p style="--x: b; --y: b; top: 1px" style:--x={v} style:--y={w}></p>
<p {...{ style: '--x: b; --y: b' }} style:--x|important="{v}" style:--y={w}></p>
<svelte:element this={'p'} style:--x={v} style:--y={w}></svelte:element>
<p style:--x="{v}{w}"></p>
