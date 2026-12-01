<script>
	let count = $state(0);
	let a = $state();
	let b = $state();
</script>

<div contenteditable bind:textContent={a}>count is <b title={count}>{count}</b>{#if count > 0}<i>{count}</i>{/if}</div>
<div contenteditable="true" bind:innerHTML={b}>count is {count}</div>
<button onclick={() => count++}>+</button>
<output>{a}|{b}</output>
