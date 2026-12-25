<script>
	let v = $state('red');
	let w = $state('2px');
	const steps = [
		() => {},
		() => { v = 'green'; },
		() => { v = null; w = null; },
		() => { v = 'red'; },
		() => { w = '5px'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:Background-Color={v} style:TOP|important={w}></p>
<p style="background-color: blue; Top: 1px; LEFT: 3px" style:BACKGROUND-color={v} style:top={w}></p>
<p {...{ style: 'BACKGROUND-COLOR: blue; left: 3px' }} style:Background-Color={v} style:Left={w}></p>
<svelte:element this={'p'} style="Top: 1px" style:toP={w} style:Color="{v}"></svelte:element>
