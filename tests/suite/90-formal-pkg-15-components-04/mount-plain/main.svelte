<script>
	import { mount } from 'svelte';
	import Child from './Child.svelte';
	const o = {"b":1,"a":null};
	const steps = [
		() => { o.b = 2; }
	];
</script>

<button onclick={() => steps.shift()()}>next</button>
<button onclick={(e) => mount(Child, { target: e.target.nextElementSibling, props: o })}>mount</button><div></div>
