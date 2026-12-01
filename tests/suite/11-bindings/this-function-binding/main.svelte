<script>
	let show = $state(true);
	let stored;
</script>

{#if show}
	<div
		bind:this={
			() => stored,
			(el) => {
				console.log('a ' + (el === null ? 'null' : el.tagName));
				stored = el;
			}
		}
	></div>
	<span bind:this={() => undefined, (el) => console.log('b ' + (el === null ? 'null' : el.tagName))}></span>
{/if}
<button onclick={() => (show = false)}>hide</button>
