<script>
	let v = $state(false);
	let o = $state({ class: 'a b' });
	let q = $state({});
	const steps = [
		() => {},
		() => { v = true; },
		() => { o = { title: 't' }; },
		() => { v = false; },
		() => { o = { class: ['b', { a: true, d: 1 }], title: 't' }; },
		() => { q = { class: 'q b' }; },
		() => { o = { class: null }; v = true; },
		() => { o = {}; q = {}; }
	];
	export function step(k) {
		steps[k]();
	}
</script>

<p {...o} class:a={v}></p>
<p class="a k" {...o} class:a={v}></p>
<p {...o} class="a k" class:b={v}></p>
<p class:b={v} {...o} {...q} class:a={!v}></p>
<svg {...o} class:a={v}></svg>
<svelte:element this={'p'} {...o} class:a={v}></svelte:element>
