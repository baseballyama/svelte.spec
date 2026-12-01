<button onclick={() => console.log('click', this === undefined)}>x</button>
<p onping={() => console.log('ping', this === undefined)}></p>
<svelte:window onping={() => console.log('window', this === undefined)} />
