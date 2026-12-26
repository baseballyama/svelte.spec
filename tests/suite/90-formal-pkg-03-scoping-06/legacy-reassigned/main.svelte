<script>
	import { say, stores, objects } from './data.js';
	let a = stores[0];
	function click0() {
		(a = stores[1]);
	}
	function click1() {
		stores[0].set(10);
		stores[1].set(20);
	}
	function click2() {
		(a = stores[2]);
	}
	function click3() {
		(a = null);
	}
</script>

<button on:click={click0}></button>
<button on:click={click1}></button>
<button on:click={click2}></button>
<button on:click={click3}></button>
{say(() => $a)}
