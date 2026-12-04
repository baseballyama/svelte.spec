<script>
	import Child from './Child.svelte';
	let on = $state(true);
	let off = $state(false);
</script>

t<p class="a">t</p><Child><div><p>t</p><section>t</section>t</div>{#each [1,2] as _}<section class="c">tt</section>{:else}<div>t</div>{/each}<section class="a"><i>t</i>{#each [] as _}<span>t</span>{/each}</section><p slot="x">t</p></Child><i class="probe"></i>

<style>
	b > :root {
		border-top-style: dotted;
	}
	section + :root {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
