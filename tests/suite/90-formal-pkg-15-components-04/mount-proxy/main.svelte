<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	let s = $state({"a":1});
	const steps = [
		() => { s.a = 2; },
		() => { s.b = 3; },
		() => { delete s.a; },
		() => { s.a = undefined; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling, props: s })}>mount</button><div></div>
