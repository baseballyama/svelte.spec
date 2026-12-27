// Turns the flat table of contents from the server into nested trees.

/**
 * @typedef {{ slug: string, number: string, annex: boolean, id: string, title: string, placeholder: boolean,
 *   clauses: { key: string, index: boolean, id: string, title: string, number: string, placeholder: boolean,
 *   headings: { id: string, title: string, number: string, level: number }[] }[] }} TocChapter
 * @typedef {{ id: string, number: string, title: string, level: number, children: TocNode[] }} TocNode
 */

/**
 * The sections of a chapter as a tree (index.md headings and clause files are level 1).
 * @param {TocChapter} chapter
 * @returns {TocNode[]}
 */
export function chapter_tree(chapter) {
	/** @type {TocNode[]} */
	const root = [];
	/** @type {TocNode[]} */
	const stack = [];

	/** @param {Omit<TocNode, 'children'>} item */
	const push = (item) => {
		/** @type {TocNode} */
		const node = { ...item, children: [] };
		while (stack.length && stack[stack.length - 1].level >= node.level) stack.pop();
		(stack.length ? stack[stack.length - 1].children : root).push(node);
		stack.push(node);
	};

	for (const clause of chapter.clauses) {
		if (!clause.index) push({ id: clause.id, number: clause.number, title: clause.title, level: 1 });
		for (const h of clause.headings) push(h);
	}
	return root;
}

/**
 * Display label of a chapter number ("Annex A" for annexes).
 * @param {{ number: string, annex: boolean }} chapter
 */
export function chapter_label(chapter) {
	return chapter.annex ? `Annex ${chapter.number}` : chapter.number;
}

/**
 * @param {TocNode} node
 * @param {string} id
 * @returns {boolean}
 */
export function contains(node, id) {
	return node.id === id || node.children.some((c) => contains(c, id));
}
