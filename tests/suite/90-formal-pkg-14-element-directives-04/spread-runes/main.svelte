<script>
	let v = $state(null);
	let w = $state('1px');
	let o = $state({ style: 'color: blue; width: 1px' });
	let q = $state({});
	const steps = [
		() => {},
		() => { v = 'red'; },
		() => { o = { title: 't' }; },
		() => { v = null; w = null; },
		() => { o = { style: 'top: 3px !important; color: blue', title: 't' }; },
		() => { q = { style: 'height: 2px; top: 4px' }; },
		() => { o = { style: null }; v = 'gray'; },
		() => { o = {}; q = {}; w = '2px'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p {...o} style:color={v}></p>
<p style="color: green; left: 1px" {...o} style:color={v}></p>
<p {...o} style="color: green; left: 1px" style:top|important={w}></p>
<p style:top={w} {...o} {...q} style:color={v}></p>
<svg {...o} style:color={v}></svg>
<svelte:element this={'p'} {...o} style:color={v}></svelte:element>
