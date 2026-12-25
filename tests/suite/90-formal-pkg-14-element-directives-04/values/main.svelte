<script>
	let v = $state(0);
	const steps = [
		() => {},
		() => { v = ''; },
		() => { v = 1; },
		() => { v = null; },
		() => { v = false; },
		() => { v = undefined; },
		() => { v = true; },
		() => { v = 'a b'; },
		() => { v = ''; },
		() => { v = '0'; },
		() => { v = null; },
		() => { v = 'null'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:--v={v}></p>
<p style="--v: base; top: 1px" style:--v="{v}"></p>
<p style:--v|important={v} style:left="1px"></p>
<p {...{ style: '--v: base' }} style:--v={v}></p>
<svelte:element this={'p'} style:--v={v}></svelte:element>
