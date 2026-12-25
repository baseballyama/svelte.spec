<script>
	let v = $state(false);
	let e = $state('');
	const steps = [
		() => {},
		() => { v = true; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p class:a={v}></p>
<p class="a" class:a={v}></p>
<p class="" class:a={v}></p>
<p class={'a'} class:a={v}></p>
<p class={null} class:a={v}></p>
<p class={undefined} class:a={v}></p>
<p class={e} class:a={v}></p>
<p class={[]} class:a={v}></p>
<p class={{ a: true, b: false }} class:a={v}></p>
<p class="{e}" class:a={v}></p>
<p {...{}} class:a={v}></p>
<p {...{ class: 'a' }} class:a={v}></p>
<p {...{ class: null }} class:a={v}></p>
<p class="b" {...{ class: undefined }} class:a={v}></p>
<svelte:element this={'p'} class:a={v}></svelte:element>
<svelte:element this={'p'} class="a" class:a={v}></svelte:element>
<svg class:a={v}><g class="a" class:a={v}></g></svg>
