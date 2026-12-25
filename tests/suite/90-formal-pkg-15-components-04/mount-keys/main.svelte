<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let s = $state({"a":1,"b":1});
	const steps = [
		() => { s.c = 3; },
		() => { delete s.a; },
		() => { delete s.c; },
		() => { s.a = 2; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling, props: s })}>mount</button><div></div>
