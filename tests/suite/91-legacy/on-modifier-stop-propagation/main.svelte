<div on:click={() => console.log('outer')}>
	<button on:click|stopPropagation={() => console.log('inner')}>x</button>
</div>
