<script lang="ts">
	import { x } from './x.js';
</script>

<button onclick={() => ([(<any>x)] = [2])}>x</button>
