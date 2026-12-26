<script module>
	import { say, stores, objects } from './data.js';
	let a = stores[0];
</script>

<script>
	function click0() {
		({ next: a } = objects[0]);
	}
	function click1() {
		stores[1].set(20);
	}
</script>

<button on:click={click0}></button>
<button on:click={click1}></button>
{say(() => $a)}
