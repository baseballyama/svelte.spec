<script>
	import Child from './Child.svelte';
	let e = '';
	function f() {}
</script>

{#if e}{let onclick = f}<button {onclick}>a</button>{:else}<button {onclick}>a</button>{/if}
<div>{const onclick = f, { onkeydown } = window}<p><button {onclick} {onkeydown}>a</button></p></div>
<button {onclick}>{const onclick = f}{onclick}</button>
