<script>
	let xs = ['a', 'b'];
</script>

<p>{#if	xs	}<b	class="k"	title	=	"t"	>if</b	>{	:else	}no{	/if	}{#each	xs	as	x	,	i	}<i>{	x	}{	i	}</i>{	/each	}{@html	'h'	}</p>
