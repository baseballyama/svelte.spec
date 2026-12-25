<script>
	import C1 from "./C1.svelte";
	import C3 from "./C3.svelte";
	import { marks } from './marks.js';
	const returned = marks();
	$effect(() => console.log(returned, marks().filter((m) => !returned.includes(m))));
</script>
<div>main</div><C1 /><C3 />
