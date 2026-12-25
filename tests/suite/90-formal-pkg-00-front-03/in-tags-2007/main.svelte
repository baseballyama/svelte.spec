<script lang="ts" >
	let xs: string[] = ['a', 'b'];
</script >

<p class="k" title = "t" >{#if xs }<b id=i >if</b >{:else }no{/if }</p ><br /><p >{#each xs as x , i (x) }<i>{ x }{ i }</i>{/each }{#key xs }{@html 'h' }{/key }</p>
