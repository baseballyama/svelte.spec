<script>
	let v = $state(true);
	const steps = [
		() => {},
		() => { v = false; },
		() => { v = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:sm:flex={v} class:hover:sm:Aa={v} class:Aa={v} class:aa={!v} class:a-b={v} class:--x={v}></p>
<p class:a&amp;b={v} class:&lt;={v} class:&#97;={!v} class:a&={v}></p>
<p class:w-[10%]={v} class:!m={v} class:1={v} class:été={v} class:constructor={v} class:.a={v} class:a.b={!v}></p>
<p {...{}} class:sm:flex={v} class:a&amp;b={v} class:Aa={v}></p>
<svelte:element this={'p'} class:sm:flex={v} class:a&amp;b={v}></svelte:element>
