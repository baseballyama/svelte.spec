<div on:click|capture={() => console.log('outer capture')} on:click={() => console.log('outer bubble')}>
	<button on:click={() => console.log('inner')}>x</button>
</div>
