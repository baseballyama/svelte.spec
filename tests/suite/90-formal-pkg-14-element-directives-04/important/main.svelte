<script>
	let c = $state('red');
	let t = $state('2px');
	const steps = [
		() => {},
		() => { c = 'green'; },
		() => { t = '4px'; },
		() => { c = null; t = null; },
		() => { c = 'red'; t = '2px'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:color|important={c} style:top={t}></p>
<p style="color: blue; top: 1px !important; left: 3px !important" style:color|important={c} style:top={t}></p>
<p {...{ style: 'color: blue; top: 1px !important' }} style:top={t} style:color|important="{c}"></p>
<svelte:element this={'p'} style:color|important={c} style:top={t}></svelte:element>
