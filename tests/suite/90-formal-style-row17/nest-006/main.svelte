<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

<Child>t<i>t</i><div class="c">{#each [1] as _}tt{:else}<section>t</section>{/each}<Child><section>t</section><p class="c" slot="x">t</p>tt</Child><div class="c"><div>t</div></div></div><p class="c" slot="x">t</p></Child><Child><p class="c" slot="x">t</p><p>t</p>tt</Child><span>t</span><Child>{#each [1,2] as _}{#each [1] as _}<section class="a">t</section><p>t</p>{/each}{:else}<section>t</section>{/each}<i>t</i><i class="a" slot="x">t</i><section>tt<span>t</span></section></Child><i class="probe"></i>

<style>
	div {
		p {
			border-top-style: dotted;
		}
	}
	.probe {
		outline-style: dotted;
	}
</style>
