<script>
	let v = $state('x');
	let w = $state('Yy');
	const steps = [
		() => {},
		() => { v = 'z'; },
		() => { v = null; },
		() => { w = null; v = 1; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:--Ab={v} style:--aB|important={w}></p>
<p style="--ab: 1; --AB: 2; --Ab: 3" style:--Ab={v}></p>
<p {...{ style: '--ab: 1; --Ab: 3' }} style:--Ab={v} style:--AB={w}></p>
<svelte:element this={'p'} style="--ab: 1" style:--Ab={v}></svelte:element>
