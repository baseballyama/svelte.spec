<script>
	let xs = ['a', 'b'];
</script>

{#snippet s (a) }<u>{a}</u>{/snippet }
<p>{#if !xs}no{:else if xs }<b>if</b>{ /if }{#await xs then v }<i>{v}</i>{ /await }{#key xs }<i>key</i>{ /key }{#each xs as x }{@const y = x }<i>{y}</i>{/each}{@render s(1) }</p>
<p {@attach () => {} } >attach</p>
