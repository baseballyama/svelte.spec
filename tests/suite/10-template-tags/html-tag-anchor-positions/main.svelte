<script>
	let raw = '<span>foo</span>';
	let maybe = false;
</script>

<button on:click={() => (raw = '<span>bar</span>')}>change</button>
<button on:click={() => (maybe = !maybe)}>maybe</button>
<div>{@html raw}{#if maybe}after{/if}</div>
<div>{#if maybe}before{/if}{@html raw}</div>
<div>before<br />{@html raw}<br />after</div>
<div>before<br />{@html raw}{#if maybe}after{/if}</div>
