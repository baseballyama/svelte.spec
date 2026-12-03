<script>
	let on = $state(true);
	let off = $state(false);
</script>

t<section class="a">t</section><x-el><div slot="y">t</div>{#each [1] as _}t{:else}{#each [] as _}<i slot="y">t</i>{:else}<p class="a" slot="x">t</p>{/each}{/each}</x-el><i class="probe"></i>

<style>
	.a + x-el {
		border-top-style: dotted;
	}
	section + x-el {
		border-right-style: dotted;
	}
	.probe {
		outline-style: dotted;
	}
</style>
