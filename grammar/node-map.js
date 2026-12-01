// Maps reference AST node types (svelte/compiler parse(..., { modern: true }))
// to grammar nonterminals, for the span comparison of the differential test
// (top-level nodes first, then the whole template tree).
//
// The comparison works on "kinds". Each reference node type has one kind.
// Each grammar nonterminal listed in `grammarKinds` matches a set of kinds;
// nonterminals that are not listed are transparent (the differential test looks
// through them for the outermost listed nonterminals).

/** Reference node type -> kind. */
export const referenceKinds = /** @type {Record<string, string>} */ ({
	Text: 'Text',
	Comment: 'Comment',
	ExpressionTag: 'ExpressionTag',
	HtmlTag: 'HtmlTag',
	ConstTag: 'ConstTag',
	DebugTag: 'DebugTag',
	RenderTag: 'RenderTag',
	DeclarationTag: 'DeclarationTag',
	AttachTag: 'AttachTag',
	IfBlock: 'IfBlock',
	EachBlock: 'EachBlock',
	AwaitBlock: 'AwaitBlock',
	KeyBlock: 'KeyBlock',
	SnippetBlock: 'SnippetBlock',
	RegularElement: 'RegularElement',
	// `title` and `slot` are classified by context (inside <svelte:head>, inside a
	// declarative shadow root); syntactically they are regular elements.
	TitleElement: 'TitleElement',
	SlotElement: 'SlotElement',
	Component: 'Component',
	SvelteBody: 'SvelteBody',
	SvelteBoundary: 'SvelteBoundary',
	SvelteComponent: 'SvelteComponent',
	SvelteDocument: 'SvelteDocument',
	SvelteElement: 'SvelteElement',
	SvelteFragment: 'SvelteFragment',
	SvelteHead: 'SvelteHead',
	SvelteSelf: 'SvelteSelf',
	SvelteWindow: 'SvelteWindow',
	SvelteOptions: 'SvelteOptions',
	// root.instance / root.module / root.css
	Script: 'Script',
	StyleSheet: 'StyleSheet'
});

const SVELTE_ELEMENTS = [
	'SvelteBody',
	'SvelteBoundary',
	'SvelteComponent',
	'SvelteDocument',
	'SvelteElement',
	'SvelteFragment',
	'SvelteHead',
	'SvelteSelf',
	'SvelteWindow'
];

/** Grammar nonterminal -> kinds it may correspond to. */
export const grammarKinds = /** @type {Record<string, string[]>} */ ({
	Text: ['Text'],
	Comment: ['Comment'],
	ExpressionTag: ['ExpressionTag'],
	HtmlTag: ['HtmlTag'],
	ConstTag: ['ConstTag'],
	DebugTag: ['DebugTag'],
	RenderTag: ['RenderTag'],
	DeclarationTag: ['DeclarationTag'],
	AttachTag: ['AttachTag'],
	IfBlock: ['IfBlock'],
	EachBlock: ['EachBlock'],
	AwaitBlock: ['AwaitBlock'],
	KeyBlock: ['KeyBlock'],
	SnippetBlock: ['SnippetBlock'],
	RegularElement: ['RegularElement', 'TitleElement', 'SlotElement'],
	// a closable element that ends in front of the start tag closing it, when it
	// is matched as part of a chain inside the content of a closable element
	RegularElementOmittedEnd: ['RegularElement'],
	TitleElement: ['TitleElement'],
	SlotElement: ['SlotElement'],
	ComponentElement: ['Component'],
	SpecialElement: SVELTE_ELEMENTS,
	// individual special elements, under either naming convention
	...Object.fromEntries(SVELTE_ELEMENTS.flatMap((k) => [[k, [k]], [k + 'Element', [k]]])),
	SvelteOptionsElement: ['SvelteOptions'],
	ScriptElement: ['Script'],
	StyleElement: ['StyleSheet']
});

/**
 * @param {string} grammarName
 * @param {string} refKind
 */
export function kindMatches(grammarName, refKind) {
	return grammarKinds[grammarName]?.includes(refKind) ?? false;
}
