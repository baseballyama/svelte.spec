<script>
	import { data } from './data.js';
</script>

<button on:click={() => (data.n += 1)}>{data.n}</button>
