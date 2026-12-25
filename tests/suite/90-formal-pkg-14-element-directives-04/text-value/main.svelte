<script>
	let w = $state(1);
	let x = $state('red');
	let e = $state(null);
	const steps = [
		() => {},
		() => { w = 20; },
		() => { x = 'blue'; },
		() => { e = 'z'; },
		() => { e = ''; w = 3; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:color="red" style:opacity="0.5" style:top=1px style:--e="" style:--q='&lt;a b' style:--u=a{x}b></p>
<p style="color: blue; --e: 1; --x: 1" style:width="{w}px" style:color|important="{x}" style:--e="" style:--x="{e}{e}"></p>
<p {...{ style: 'color: blue; --e: 1' }} style:height="{w}{w}px" style:color="green" style:--e=""></p>
<svelte:element this={'p'} style:color=red style:--x="a {x} {w}"></svelte:element>
