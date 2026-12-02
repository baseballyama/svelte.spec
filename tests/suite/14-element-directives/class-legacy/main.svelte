<svelte:options runes={false} />

<script>
	let foo = true;
	let bar = true;
	let unused;
	let myClass = 'one two';
	let user = { active: true };
	let attributes = { role: 'button' };
	function isActive(user) {
		return user.active;
	}
</script>

<button on:click={() => { foo = false; myClass = 'one'; user = { active: false }; attributes = { 'aria-label': 'Test' }; }}>change</button>
<div class:foo class:bar class:unused></div>
<div class={myClass} class:three={true}></div>
<div class:active={isActive(user)}></div>
<div class={myClass} class:three={true} {...attributes}></div>
<div class="x" class:one={true} class:two={true}></div>
