<button
	on:click|stopImmediatePropagation={() => console.log('first')}
	on:click={() => console.log('second')}>x</button>
