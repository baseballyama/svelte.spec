<script>
	let v = $state(null);
	let v2 = $state(null);
	let e = $state('');
	const steps = [
		() => {},
		() => { v = 'red'; v2 = '1px'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p style:color={v}></p>
<p style="" style:color={v}></p>
<p style={null} style:color={v}></p>
<p style={undefined} style:color={v}></p>
<p style={e} style:color={v}></p>
<p style="{e}" style:color|important={v}></p>
<p style="color: blue" style:color={v}></p>
<p style={'COLOR: blue !important;'} style:color={v}></p>
<p style:color=""></p>
<p style:color={v} style:top="{e}"></p>
<p style="left: 1px" style:color={v}></p>
<p {...{}} style:color={v}></p>
<p {...{ style: null }} style:color={v}></p>
<p {...{ style: 'color: blue' }} style:color={v}></p>
<p style="color: blue" {...{ style: undefined }} style:top={v2}></p>
<svelte:element this={'p'} style:color={v}></svelte:element>
<svelte:element this={'p'} style="color: blue" style:color={v}></svelte:element>
<svg style:color={v}><g style="" style:color={v}></g></svg>
