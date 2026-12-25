<script>
	let t = $state('p');
	let v = $state('red');
	let v2 = $state('1px');
	let b = $state('color: blue; left: 1px');
	const steps = [
		() => {},
		() => { v = null; },
		() => { t = 'div'; },
		() => { t = null; v = 'green'; },
		() => { t = 'section'; b = 'top: 5px'; v2 = null; },
		() => { v = 'blue'; },
		() => { t = 'svg'; v2 = '2px'; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<svelte:element this={t} style={b} style:color={v} style:top|important="{v2}"><p style:color={v}></p></svelte:element>
<svelte:element this={t} {...{ style: b }} style:color={v}></svelte:element>
